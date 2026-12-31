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
 eq("author.reproduction.summary",replay.summary,{passed:784,total:784,failed:0});
 eq("author.reproduction.whole",JSON.stringify(replay,null,2)+"\n",B.authorChecks);
 const ds=S.scan(B.source),own=ds.filter(x=>!x.private),parent=S.scan(B.parentSource);
 const pub=P.blocks(B.public),full=P.blocks(B.full),inherited=P.blocks(B.parentFull);
 const bodyCount=a=>a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
 const counts=a=>({queries:a.length,arguments:a.reduce((n,x)=>n+x.args.length,0),body_assertions:bodyCount(a)});
 eq("source.declarations",ds.length,18);eq("source.private",ds.filter(x=>x.private).length,12);eq("source.public",own.length,6);
 eq("counts.public",counts(pub),{queries:6,arguments:80,body_assertions:4});
 eq("counts.parent",counts(inherited),{queries:301,arguments:2484,body_assertions:167});
 eq("counts.full",counts(full),{queries:307,arguments:2564,body_assertions:171});
 eq("counts.api-public",counts(pub),api.counts.public);eq("counts.api-parent",counts(inherited),api.counts.inherited);eq("counts.api-full",counts(full),api.counts.full);
 eq("queries.unique",new Set(full.map(x=>x.query)).size,307);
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
 const ownerKeys=["parentSource","coreDonor","flatDonor","growing","coupled","uniform","older","carryData","donor75"];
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
 eq("copied.count",api.copied_private_declarations.length,6);
 for(const c of api.copied_private_declarations){
  const d=ds.find(x=>x.name===c.name),donorKey=Object.keys(ids).find(k=>ids[k].git_blob===c.source.git_blob);
  add("copy.donor-found."+c.name,!!donorKey);
  const donor=donorKey&&S.scan(B[donorKey]).find(x=>x.name===c.name);
  eq("copy.target."+c.name,d&&clean(d.declaration),c.declaration);eq("copy.donor."+c.name,donor&&clean(donor.declaration),c.declaration);
  eq("copy.inverse."+c.name,iv.copied_private_declarations.find(x=>x.name===c.name),c);eq("copy.api-owner."+c.name,c.owner,donor&&donor.namespace);
 }
 for(const name of ["Cell","GCell"]){const x=ds.find(d=>d.name===name),y=S.scan(B.coreDonor).find(d=>d.name===name);eq("copy.scalar-def."+name,clean(x.body),clean(y.body));}
 const gd=ds.find(d=>d.name==="ten_phase_fifteen_departure"),gp=parent.find(d=>d.name==="ten_phase_to_existing_exit");
 const ed=ds.find(d=>d.name==="seventeen_fifteen_departure_transport"),ep=parent.find(d=>d.name==="seventeen_fifteen_variable_transport");
 eq("generic.binders",gd.binders,gp.binders);eq("generic.arguments",gd.args,gp.args);eq("generic.arity",gd.arity,24);
 eq("endpoint.binders",ed.binders,ep.binders);eq("endpoint.arguments",ed.args,ep.args);eq("endpoint.arity",ed.arity,17);
 for(const [label,d,p]of [["generic",gd,gp],["endpoint",ed,ep]]){const n=P.top(d.type,"∧");add(label+".conjunction-present",n>=0);eq(label+".whole-parent-first",norm(strip(d.type.slice(0,n))),norm(strip(p.type)));}
 eq("generic.parent-call-once",(P.mask(gd.body).match(/\bten_phase_to_existing_exit\b/g)||[]).length,1);
 eq("endpoint.parent-call-once",(P.mask(ed.body).match(/\bseventeen_fifteen_variable_transport\b/g)||[]).length,1);
 add("endpoint.same-system",ed.body.includes("have system := old.1.1.1"));
 add("endpoint.same-ordered-system",ed.body.includes("⟨large, width, ctx, _aa, _ar, au, av, _endA, _endR, endU, endV,\n      _mapA, _mapR, mapU, mapV, _ports⟩"));
 add("endpoint.same-supplied-exit",ed.body.includes("fifteen_refines_supplied_walk W P q h p g u v 7 (3 + k)\n    ctx au av endU endV mapU mapV room exited supplied.2.2.1"));
 add("endpoint.room-internal",ed.body.includes("have center := supplied.1"));

 add("endpoint.same-before",ed.body.includes("room exited supplied.2.2.1"));
 const proof=ds.find(d=>d.name==="fifteen_from_supplied_middle").body;
 const before=(a,b)=>proof.indexOf(a)>=0&&proof.indexOf(b)>proof.indexOf(a);
 add("room.current-before-map",before("have hereRoom : s < W","have qc := actual_growing_cell"));
 add("room.current-nine-before-strict-exit",before("have currentBand : NineBandAt","have interior : s < j"));
 add("room.strict-exit-before-following-room",before("have interior : s < j","have nextRoom : s + 1 < W"));
 add("room.following-before-q-map",before("have nextRoom : s + 1 < W","have qc2 := actual_growing_cell"));
 add("room.following-before-u-map",before("have nextRoom : s + 1 < W","have uc2 := actual_ng_cell"));
 add("guard.current-complete",proof.includes("nine_band_step P g (s - 1) ag gend guard"));
 add("guard.following-complete",proof.includes("nine_band_step P g s ag gend guard"));
 add("guard.split-before-scalar",before("rcases nextStep with nextBand | nextLow","fifteen_nine_ports"));
 add("guard.nine-established-before-scalar",before("have nextNine : g (s + 1) = 9","fifteen_nine_ports"));
 add("low.same-before-used",proof.includes("have beforeBand := before (s + 1) (by omega) earlier"));
 add("low.true-before-nine",proof.includes("have nine : g (s + 1) = 9 := beforeBand.1.1.1"));
 add("low.original-exit-retained",proof.includes("exact Or.inl ⟨same, by simpa only [same] using exited⟩"));
 add("continued.same-exit-bound",proof.includes("have nextInterior : s + 1 < j")&&proof.includes("rw [same] at nextNine"));
 add("growing.outer-inlet",ds.find(d=>d.name==="GCell").body.includes("y + 10 * (lo + outer) = x + previous + l + b"));
 add("growing.true-reflected-offset",ds.find(d=>d.name==="actual_growing_cell").type.includes("(carry a (L - (i - 1)))"));
 add("growing.following-true-inlets",proof.includes("rw [qh (s + 1) (by omega), previous, fifteen, ql1, qb1] at qc2"));
 add("following.h-inputs",proof.includes("rw [hp (s + 1) (by omega), hl1, hb1] at hc2"));
 add("following.p-nine-output",proof.includes("rw [pg (s + 1) (by omega), pl0, pb1, nextNine] at pc2"));
 add("following.u-true-inlets",proof.includes("rw [uv (s + 1) nextRoom, ulNext, ubNext] at uc2"));
 add("following.v-true-inlets",proof.includes("rw [vq (s + 1) nextRoom, vlNext, vbNext] at vc2"));
 add("following.actual-bit-bounds",proof.includes("carry_bounded u W hu.2.2.1")&&proof.includes("carry_bounded v W hv.2.2.1"));
 eq("full-coupled-transports",(proof.match(/\bnine_coupled_at\b/g)||[]).length,2);
 eq("full-growing-transports",(proof.match(/\bgrowing_nine_at\b/g)||[]).length,2);
 const donor=ds.find(d=>d.name==="fifteen_following_nine"),oldDonor=S.scan(B.donor75).find(d=>d.name==="fifteen_following_nine");
 eq("donor75.complete-literal",clean(donor.declaration),clean(oldDonor.declaration));
 eq("donor75.ordered-13-arguments",donor.args,oldDonor.args);
 for(const name of ["Cell","GCell"]){const d=ds.find(x=>x.name===name),o=S.scan(B.donor75).find(x=>x.name===name);eq("donor75.cell-def."+name,clean(d.body),clean(o.body));}
 add("scalar.helper-output-h-phase",ds.find(d=>d.name==="fifteen_nine_ports").type.includes("hl = 1 ∧ hb = 0"));
 add("scalar.helper-input-h-phase",ds.find(d=>d.name==="fifteen_nine_ports").binders.includes("(hc : Cell h p 1 1 hl hb)"));
 add("scalar.helper-p-nine",ds.find(d=>d.name==="fifteen_nine_ports").binders.includes("(pc : Cell p 9 0 1 pl pb)"));
 add("scalar.no-shared-domain-reproof",!/\b(h_one_one_p_zero_one_domain|following_six_cells)\b/.test(P.mask(B.source)));
 const data=ds.find(d=>d.name==="FifteenDepartureData").body,next=ds.find(d=>d.name==="FifteenFollowingAt").body,refinement=ds.find(d=>d.name==="FifteenDepartureRefinement").body;
 const currentSpans=[
 "TenPhaseMiddleAt W P q h p g u v (s - 1) m n",
 "carry u (W - s) = (m + n) % 2 ∧ carry v (W - s) = n",
 "carry u (W - s) = m ∧ carry v (W - s) + n = 1",
 "s < W ∧ s + 1 < W ∧ q s = 15",
 "h s = 14 ∧ p s = 9 ∧ g s = 9",
 "GrowingCoupledNineAt W P q h p g s",
 "u s = 3 + 10 * carry u (W - s) + 5 * carry v (W - s)",
 "v s = 7 + 10 * carry v (W - s)",
 "carry u (s + 1) = carry u (W - s) ∧ carry u (W - (s + 1)) = 1",
 "carry v (s + 1) = carry v (W - s) ∧ carry v (W - (s + 1)) = 0",
 "carry q (s + 1) = 1 ∧ carry q (W - s) = 1",
 "carry h (s + 1) = 1 ∧ carry h (P - (s + 1)) = 1",
 "carry p (s + 1) = 0 ∧ carry p (P - (s + 1)) = 1",
 "j = s + 1 ∧ GrowingCoupledLowExit W P q h p g (s + 1)",
 "s + 1 < j ∧ FifteenFollowingAt W P q h p g u v s"
 ];
 currentSpans.forEach((s,i)=>add("departure.port."+i,norm(data).includes(norm(s))));
 const nextSpans=[
 "GrowingCoupledNineAt W P q h p g (s + 1)",
 "h (s + 1) = 14 ∧ p (s + 1) = 9 ∧ g (s + 1) = 9",
 "carry h (s + 2) = 1 ∧ carry h (P - (s + 2)) = 0",
 "carry p (s + 2) = 0 ∧ carry p (P - (s + 2)) = 1",
 "carry u (s + 2) = 1 ∧ carry v (s + 2) = 0",
 "q (s + 1) = 8",
 "v (s + 1) + carry v (W - s) = 4",
 "u (s + 1) + (carry u (W - s) + carry v (W - s) + 1) / 2 = 12",
 "carry u (W - (s + 2)) = (carry u (W - s) + carry v (W - s)) % 2",
 "carry v (W - (s + 2)) = carry v (W - s)",
 "carry q (s + 2) = 0 ∧ carry q (W - (s + 1)) = 0",
 "q (s + 1) = 17 ∧ v (s + 1) = 8",
 "u (s + 1) + carry u (W - s) = 14",
 "carry u (W - (s + 2)) = carry u (W - s)",
 "carry v (W - (s + 2)) + carry v (W - s) = 1",
 "carry q (s + 2) = 1 ∧ carry q (W - (s + 1)) = 1"
 ];
 nextSpans.forEach((s,i)=>add("continued.port."+i,norm(next).includes(norm(s))));
 add("no-flat-relabel",own.filter(d=>d.kind==="def").every(d=>!/\bFlatNineAt\b/.test(d.body)));
 const walk=ds.find(d=>d.name==="fifteen_refines_supplied_walk").body;
 add("walk.same-last-middle",walk.includes("walk (count - 1) (by omega)"));
 add("walk.exact-index",walk.includes("i + 2 * (count - 1) + 1 = i + 2 * count - 1"));
 add("walk.same-before-restriction",walk.includes("(fun t first last => before t (by omega) last)"));
 add("refinement.positive-count",refinement.includes("∀ count, 0 < count"));
 add("refinement.same-walk",refinement.includes("TenPhaseWalk W P q h p g u v i count"));
 add("refinement.same-departure",refinement.includes("q (i + 2 * count) = 15"));
 add("refinement.same-exit",refinement.includes("FifteenDepartureData W P q h p g u v (i + 2 * count) j m n"));
 const watched=new Set(["L","W","P","J","q","h","p","g","u","v","s","i","j","m","n","k","count"]);
 for(const d of own.filter(x=>x.kind==="def")){
  const bound=new Set(d.args);for(const m of d.body.matchAll(/[∀∃]\s+([^,]+),/g))for(const x of m[1].match(/[A-Za-z_]\w*/g)||[])bound.add(x);
  const missing=[...new Set(d.body.match(/[A-Za-z_]\w*/g)||[])].filter(x=>watched.has(x)&&!bound.has(x));
  eq("public.bound-identifiers."+d.name,missing,[]);
 }
 eq("source.imports",[...B.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]);
 add("source.no-implicit",B.source.includes("set_option autoImplicit false"));add("source.no-async",B.source.includes("set_option Elab.async false"));
 for(const t of ["by_contra","Nat.find","sorry","admit","native_decide","axiom","unsafe","decide","interval_cases","fin_cases"]){const re=new RegExp("\\b"+t.replace(".","\\.")+"\\b");add("source.no-"+t,!re.test(P.mask(B.source)));}
 add("audit.carry-owner",B.full.includes("DecimalDigits.carry q =")&&!/\bFoldedDecimal\.carry\b/.test(P.mask(B.full)));
 eq("inverse.source-before",iv.source.before,null);eq("inverse.source-body",iv.source.added_bytes,B.source);
 eq("inverse.public-before",iv.public_audit.before,null);eq("inverse.public-body",iv.public_audit.added_bytes,B.public);
 let fwd=B.parentFull;const ops=[...iv.full_audit.operations].sort((a,b)=>b.offset-a.offset);
 for(let i=0;i<ops.length;i++){const o=ops[i];eq("inverse.before-span."+i,fwd.slice(o.offset,o.offset+o.old.length),o.old);fwd=fwd.slice(0,o.offset)+o.new+fwd.slice(o.offset+o.old.length);}
 eq("inverse.full-forward",fwd,B.full);let rev=fwd;
 for(let i=ops.length-1;i>=0;i--){const o=ops[i];eq("inverse.after-span."+i,rev.slice(o.offset,o.offset+o.new.length),o.new);rev=rev.slice(0,o.offset)+o.old+rev.slice(o.offset+o.new.length);}
 eq("inverse.full-reverse",rev,B.parentFull);
 eq("inverse.parent-id",iv.full_audit.before,ids.parentFull);eq("inverse.full-id",iv.full_audit.after,ids.full);
 eq("q1.parallel-source-unchanged",iv.unchanged_q1_source,ids.q1Source);
 const history=JSON.parse(B.history),cc=JSON.parse(B.correctionComplete),cr=JSON.parse(B.correctionReceipt);
 eq("q1.qualification-complete",history.q1_scope_qualification.complete,ids.correctionComplete);
 eq("q1.qualification-receipt",history.q1_scope_qualification.receipt,ids.correctionReceipt);
 eq("q1.qualification-receipt-binding",cr.complete,ids.correctionComplete);
 for(const m of cc.members)eq("q1.qualification-member."+m.path,H.ident(m.body),m.identity);
 add("raw17.no-return-argument",!/\b(FirstGReturn|PostReturn)\b/.test(ed.binders));
 add("raw17.prose-explicit",history.q1_scope_qualification.meaning.includes("no FirstGReturn/PostReturn argument"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.295.q15-independent-checks.v1",mode:"SOURCE_DATA_ONLY",summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},checks,author_reproduction:{summary:replay.summary,byte_exact:JSON.stringify(replay,null,2)+"\n"===B.authorChecks},inventory:{public:counts(pub),inherited:counts(inherited),full:counts(full)},execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};