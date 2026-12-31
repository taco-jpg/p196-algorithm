"use strict";
return function review(B,M,helperText){
 const H=Function(helperText.hash)(),S=Function(helperText.scanner)(),P=Function(helperText.parser)();
 const checks=[],add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(!ok?{detail}: {})});
 const eq=(id,a,b)=>add(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const norm=s=>P.mask(clean(s)).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const strip=s=>{s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}};
 const fullType=d=>d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+clean(d.body)+")":clean(d.type);
 const ids={};for(const [k,b] of Object.entries(B)){ids[k]=H.ident(b);eq("input."+k,ids[k],M.inputs[k].identity);}
 const packet=JSON.parse(B.complete),receipt=JSON.parse(B.receipt),api=JSON.parse(B.api),iv=JSON.parse(B.inverse);
 eq("carrier.member-count",packet.members.length,14);eq("receipt.complete",receipt.complete,ids.complete);
 for(const m of packet.members){eq("member.hash."+m.path,H.ident(m.body),m.identity);const r=receipt.members.find(x=>x.path===m.path);eq("member.receipt."+m.path,r&&r.identity,m.identity);const k=Object.keys(ids).find(x=>ids[x].git_blob===m.identity.git_blob);add("member.input."+m.path,k!==undefined&&B[k]===m.body);}
 const ain=JSON.parse(B.authorInputs);eq("author.input-count",Object.keys(ain.inputs).length,14);
 for(const [k,id]of Object.entries(ain.inputs))eq("author.input."+k,ids[k],id);
 eq("author.checker",ids.authorChecker,ain.checker);eq("author.expected-report",ids.authorChecks,ain.expected_report);
 const authorInputs=Object.fromEntries(Object.keys(ain.inputs).map(k=>[k,{body:B[k],identity:ids[k]}]));
 const replay=Function(B.authorChecker)()(authorInputs);
 eq("author.reproduction.summary",replay.summary,{passed:765,total:765,failed:0});
 eq("author.reproduction.whole",JSON.stringify(replay,null,2)+"\n",B.authorChecks);
 const ds=S.scan(B.source),own=ds.filter(x=>!x.private),parent=S.scan(B.parentSource);
 const pub=P.blocks(B.public),full=P.blocks(B.full),inherited=P.blocks(B.parentFull);
 const bodyCount=a=>a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
 const counts=a=>({queries:a.length,arguments:a.reduce((n,x)=>n+x.args.length,0),body_assertions:bodyCount(a)});
 eq("source.declarations",ds.length,18);eq("source.private",ds.filter(x=>x.private).length,13);eq("source.public",own.length,5);
 eq("counts.public",counts(pub),{queries:5,arguments:70,body_assertions:3});
 eq("counts.parent",counts(inherited),{queries:301,arguments:2484,body_assertions:167});
 eq("counts.full",counts(full),{queries:306,arguments:2554,body_assertions:170});
 eq("counts.api-public",counts(pub),api.counts.own);eq("counts.api-parent",counts(inherited),api.counts.inherited);eq("counts.api-full",counts(full),api.counts.full);
 eq("queries.unique",new Set(full.map(x=>x.query)).size,306);
 for(let i=0;i<inherited.length;i++){const a=inherited[i],b=full[i];eq("parent.order."+i,b.query,a.query);eq("parent.assertion."+i,b.block,a.block);eq("parent.arguments."+i,b.args,a.args);}
 for(let i=0;i<own.length;i++){
  const d=own[i],a=pub[i],b=full[inherited.length+i],meta=api.public[i],q=d.qualified;
  eq("public.order."+i,a.query,q);eq("public.binders."+q,norm(a.binders),norm(d.binders));eq("public.args."+q,a.args,d.args);
  eq("public.type."+q,norm(a.type),norm(fullType(d)));eq("public.full-assertion."+q,b.block,a.block);
  eq("public.full-query."+q,b.query,q);
  add("public.own-namespace."+q,a.opens.includes(d.namespace));add("full.own-namespace."+q,b.opens.includes(d.namespace));
  eq("api.name."+q,meta.name,q);eq("api.kind."+q,meta.kind,d.kind);eq("api.header."+q,meta.header,d.header);
  eq("api.binders."+q,meta.binders,d.binders);eq("api.args."+q,meta.args,d.args);eq("api.arity."+q,meta.arity,d.arity);
  eq("api.type."+q,meta.type,clean(d.type));eq("api.body."+q,meta.body,d.kind==="def"?clean(d.body):null);
  eq("api.declaration."+q,meta.source_declaration,clean(d.declaration));
  if(d.kind==="def")eq("public.rfl."+q,norm(a.proof),"exact Iff.rfl");
  else eq("public.application."+q,norm(a.proof),norm("exact "+q+" "+d.args.join(" ")));
 }
 const ownerKeys=["parentSource","coreDonor","flatDonor","growing","coupled","uniform","older","carryData","longPhase"];
 const owners=ownerKeys.flatMap(k=>S.scan(B[k]).map(d=>({...d,owner:k})));
 eq("imported.contract-count",api.used_imported_contracts.length,25);
 for(const c of api.used_imported_contracts){
  const a=inherited.find(x=>x.query===c.query);add("imported.present."+c.query,!!a);
  if(!a)continue;
  eq("imported.assertion."+c.query,norm(c.full_assertion),norm(a.block));eq("imported.binders."+c.query,c.binders,a.binders);
  eq("imported.arguments."+c.query,c.args,a.args);eq("imported.arity."+c.query,c.arity,a.args.length);
  eq("imported.type."+c.query,c.type,a.type);eq("imported.proof."+c.query,c.proof,a.proof);
  const d=owners.find(x=>x.qualified===c.query);
  if(d){eq("owner.binders."+c.query,norm(c.binders),norm(d.binders));eq("owner.arguments."+c.query,c.args,d.args);eq("owner.type-body."+c.query,norm(c.type),norm(fullType(d)));}
  else add("owner.foundation."+c.query,/^(DecimalDigits|FoldedDecimal)\./.test(c.query)&&B.Foundation.includes(c.query.split(".").at(-1)));
 }
 eq("copied.count",api.copied_private_declarations.length,8);
 for(const c of api.copied_private_declarations){
  const d=ds.find(x=>x.name===c.name),donorKey=Object.keys(ids).find(k=>ids[k].git_blob===c.source.git_blob);
  add("copy.donor-found."+c.name,!!donorKey);
  const donor=donorKey&&S.scan(B[donorKey]).find(x=>x.name===c.name);
  eq("copy.target."+c.name,d&&clean(d.declaration),c.declaration);eq("copy.donor."+c.name,donor&&clean(donor.declaration),c.declaration);
  eq("copy.inverse."+c.name,iv.copied_private_declarations.find(x=>x.name===c.name),{name:c.name,source:c.source,declaration:c.declaration});eq("copy.api-owner."+c.name,c.owner,donor&&donor.namespace);
 }
 for(const name of ["Cell","GCell"]){const x=ds.find(d=>d.name===name),y=S.scan(B.coreDonor).find(d=>d.name===name);eq("copy.scalar-def."+name,clean(x.body),clean(y.body));}
 const gd=ds.find(d=>d.name==="ten_phase_one_departure"),gp=parent.find(d=>d.name==="ten_phase_to_existing_exit");
 const ed=ds.find(d=>d.name==="seventeen_fifteen_one_transport"),ep=parent.find(d=>d.name==="seventeen_fifteen_variable_transport");
 eq("generic.binders",gd.binders,gp.binders);eq("generic.arguments",gd.args,gp.args);eq("generic.arity",gd.arity,24);
 eq("endpoint.binders",ed.binders,ep.binders);eq("endpoint.arguments",ed.args,ep.args);eq("endpoint.arity",ed.arity,17);
 for(const [label,d,p]of [["generic",gd,gp],["endpoint",ed,ep]]){const n=P.top(d.type,"∧");add(label+".conjunction-present",n>=0);eq(label+".whole-parent-first",norm(strip(d.type.slice(0,n))),norm(strip(p.type)));}
 eq("generic.parent-call-once",(P.mask(gd.body).match(/\bten_phase_to_existing_exit\b/g)||[]).length,1);
 eq("endpoint.parent-call-once",(P.mask(ed.body).match(/\bseventeen_fifteen_variable_transport\b/g)||[]).length,1);
 add("endpoint.same-system",ed.body.includes("have system := old.1.1.1"));
 add("endpoint.same-ordered-system",ed.body.includes("⟨large, width, ctx, _aa, _ar, au, av, _endA, _endR, endU, endV,\n      _mapA, _mapR, mapU, mapV, _ports⟩"));
 add("endpoint.same-supplied-exit",ed.body.includes("one_refines_supplied_walk W P q h p g u v 7 (3 + k)\n    ctx au av endU endV mapU mapV room exited"));
 add("endpoint.room-internal",ed.body.includes("have center := supplied.1"));
 const proof=ds.find(d=>d.name==="one_from_supplied_middle").body;
 const before=(a,b)=>proof.indexOf(a)>=0&&proof.indexOf(b)>proof.indexOf(a);
 add("room.current-before-cell",before("have hd : d < W","have uc := actual_ng_cell"));
 add("room.current-flat-before-strict-exit",before("have flatD : FlatNineAt","have interior : d < j"));
 add("room.strict-exit-before-following-room",before("have interior : d < j","have nextRoom : d + 1 < W"));
 add("room.following-before-u-map",before("have nextRoom : d + 1 < W","have uc2 := actual_ng_cell"));
 add("room.following-before-q-map",before("have nextRoom : d + 1 < W","have qc2 := actual_growing_cell"));
 add("room.following-flat-before-final-gap",before("have nextFlat : FlatNineAt","have gap : d + 2 ≤ j"));
 add("room.final-gap-before-result",before("have gap : d + 2 ≤ j","refine ⟨gap, ?_⟩"));
 eq("guard.true-band-step-count",(proof.match(/\bnine_band_step\b/g)||[]).length,2);
 add("growing.outer-inlet",ds.find(d=>d.name==="GCell").body.includes("y + 10 * (lo + outer) = x + previous + l + b"));
 add("growing.true-reflected-offset",ds.find(d=>d.name==="actual_growing_cell").type.includes("(carry a (L - (i - 1)))"));
 add("growing.next-outer-current-cut",proof.includes("rw [qh (d + 1) (by omega), nextPrevious, qone, qlNext, qbCurrent] at qc2"));
 add("uv.true-inlet-carry-bounds",proof.includes("carry_bounded u W hu.2.2.1")&&proof.includes("carry_bounded v W hv.2.2.1"));
 const data=ds.find(d=>d.name==="TenOneDepartureData").body,refine=ds.find(d=>d.name==="TenOneDepartureRefinement").body;
 const snippets=[
 "TenPhaseMiddleAt W P q h p g u v (d - 1) m n",
 "d < W ∧ d + 1 < W",
 "u d = 10 * carry u (W - d) + 5 * carry v (W - d)",
 "v d = 10 * carry v (W - d)",
 "carry u (d + 1) = carry u (W - d) ∧ carry u (W - (d + 1)) = 0",
 "carry v (d + 1) = carry v (W - d) ∧ carry v (W - (d + 1)) = 0",
 "carry u (d + 2) = 0 ∧ carry v (d + 2) = 0",
 "v (d + 1) + carry v (W - d) = 4",
 "u (d + 1) + (carry u (W - d) + carry v (W - d) + 1) / 2 = 2",
 "(carry u (W - d) + carry v (W - d)) % 2",
 "carry v (W - (d + 2)) = carry v (W - d)",
 "q (d + 1) = 17 ∧ v (d + 1) = 8",
 "u (d + 1) + carry u (W - d) = 4",
 "carry v (W - (d + 2)) + carry v (W - d) = 1"
 ];snippets.forEach((s,i)=>add("data.port."+i,norm(data).includes(norm(s))));
 add("refinement.positive-count",refine.includes("∀ count, 0 < count"));
 add("refinement.same-walk",refine.includes("TenPhaseWalk W P q h p g u v i count"));
 add("refinement.same-departure",refine.includes("q (i + 2 * count) = 1"));
 add("refinement.two-bound-witnesses",refine.includes("∃ m n, i + 2 * count + 2 ≤ j"));
 add("walk.same-last-middle",ds.find(d=>d.name==="one_refines_supplied_walk").body.includes("walk (count - 1) (by omega)"));
 eq("source.imports",[...B.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]);
 add("source.no-implicit",B.source.includes("set_option autoImplicit false"));add("source.no-async",B.source.includes("set_option Elab.async false"));
 for(const t of ["by_contra","Nat.find","sorry","admit","native_decide","axiom","decide","interval_cases","fin_cases"]){const re=new RegExp("\\b"+t.replace(".","\\.")+"\\b");add("source.no-"+t,!re.test(P.mask(B.source)));}
 add("audit.carry-owner",B.full.includes("DecimalDigits.carry q =")&&!/\bFoldedDecimal\.carry\b/.test(P.mask(B.full)));
 eq("inverse.source-before",iv.source.before,null);eq("inverse.source-body",iv.source.added_bytes,B.source);
 eq("inverse.public-before",iv.public_audit.before,null);eq("inverse.public-body",iv.public_audit.added_bytes,B.public);
 let fwd=B.parentFull;const ops=[...iv.full_audit.operations].sort((a,b)=>b.offset-a.offset);
 for(let i=0;i<ops.length;i++){const o=ops[i];eq("inverse.before-span."+i,fwd.slice(o.offset,o.offset+o.old.length),o.old);fwd=fwd.slice(0,o.offset)+o.new+fwd.slice(o.offset+o.old.length);}
 eq("inverse.full-forward",fwd,B.full);let rev=fwd;
 for(let i=ops.length-1;i>=0;i--){const o=ops[i];eq("inverse.after-span."+i,rev.slice(o.offset,o.offset+o.new.length),o.new);rev=rev.slice(0,o.offset)+o.old+rev.slice(o.offset+o.new.length);}
 eq("inverse.full-reverse",rev,B.parentFull);
 eq("inverse.parent-id",iv.full_audit.before,ids.parentFull);eq("inverse.full-id",iv.full_audit.after,ids.full);
 const cc=JSON.parse(B.correctionComplete),cr=JSON.parse(B.correctionReceipt),ci=JSON.parse(B.argumentInverse),qual=JSON.parse(B.qualification);
 eq("qualification.member-count",cc.members.length,3);eq("qualification.receipt",cr.complete,ids.correctionComplete);
 for(const m of cc.members)eq("qualification.member."+m.path,H.ident(m.body),m.identity);
 eq("qualification.original",ci.before,ids.argument);eq("qualification.selected",ci.after,ids.correctedArgument);
 eq("qualification.one-span",ci.operations.length,1);
 const o=ci.operations[0];eq("qualification.original-occurrences",B.argument.split(o.old).length-1,1);
 eq("qualification.forward",B.argument.replace(o.old,o.new),B.correctedArgument);eq("qualification.reverse",B.correctedArgument.replace(o.new,o.old),B.argument);
 for(const k of ["source","public","full","api"])eq("qualification.unchanged."+k,qual.unchanged[k],ids[k]);
 add("qualification.raw-scope-explicit",B.correctedArgument.includes("no FirstGReturn or PostReturn argument"));
 for(const d of own)add("raw.no-return-input."+d.name,!/\b(FirstGReturn|PostReturn)\b/.test(d.binders));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.295.q1-independent-checks.v1",mode:"SOURCE_DATA_ONLY",summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},checks,author_reproduction:{summary:replay.summary,byte_exact:JSON.stringify(replay,null,2)+"\n"===B.authorChecks},inventory:{public:counts(pub),inherited:counts(inherited),full:counts(full)},execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};