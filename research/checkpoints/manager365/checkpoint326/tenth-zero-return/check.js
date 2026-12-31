function checkSeventeenTenth(H,P,A,F,I,M){
 const out=[],norm=s=>s.replace(/\s+/g," ").trim(),trim=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const compact=x=>{const s=typeof x==="string"?x:JSON.stringify(x);return s&&s.length>300?{representation:typeof x==="string"?"UTF8_TEXT":"JSON",identity:H.ident(s),...(Array.isArray(x)?{length:x.length}:{})}:x;};
 const check=(name,pass,details=null)=>out.push({name,pass:!!pass,details});
 const eq=(name,actual,expected)=>check(name,JSON.stringify(actual)===JSON.stringify(expected),{actual:compact(actual),expected:compact(expected)});
 const clean=s=>P.scan(s).map(d=>{const declaration=trim(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const [key,v]of Object.entries(M.inputs))eq("input identity "+key,H.ident(I[key]),v.identity);
 const api=JSON.parse(I.api),inv=JSON.parse(I.inverse),supply=JSON.parse(I.supply),ds=clean(I.source),parent=clean(I.parentSource);
 const pub=ds.filter(d=>!d.private),get=n=>ds.find(d=>d.name===n);
 eq("public names",pub.map(d=>d.name),["SeventeenHighZeroTenthData","same_seventeen_tenth_return"]);
 eq("declaration count",ds.length,12);
 eq("public arities",pub.map(d=>d.arity),[9,17]);
 eq("sole import",[...I.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenNinthReturn"]);
 eq("source options",[...I.source.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 check("no unproved/native declaration",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(P.mask(I.source)));
 check("no warning suppression",!/set_option\s+(?:linter|warningAsError)/.test(P.mask(I.source)));
 check("no reserved proof-local prefix/cases name",!/\b(?:have|let|def|theorem)\s+(?:prefix|cases)\s*[:(]/.test(P.mask(I.source)));
 for(const d of ds){
  const rec=api.own.find(x=>x.qualified===d.qualified);
  check("own API present "+d.name,!!rec);
  if(rec)for(const k of ["kind","private","header","binders","args","arity","type","body","declaration"])eq("own API "+d.name+" "+k,d[k],rec[k]);
 }
 const owners=Object.fromEntries(["parentSource","firstOwner","forcedOwner","growingOwner","coupledOwner","bandOwner","entryOwner"].map(k=>[H.ident(I[k]).git_blob,{text:I[k],decls:clean(I[k])}]));
 for(const rec of api.used_imported){
  const sha=typeof rec.owner==="string"?rec.owner:rec.owner.git_blob,o=owners[sha],d=o?.decls.find(d=>d.qualified===rec.qualified);
  check("used exact owner "+rec.qualified,!!d);
  if(d)for(const k of ["header","binders","args","arity","type","body","declaration"]){const r=k==="body"||k==="declaration"?trim(rec[k]):rec[k];eq("used API "+rec.qualified+" "+k,d[k],r);}
 }
 eq("literal helper count",api.literal_helpers.length,5);
 for(const h of api.literal_helpers){
  eq("literal owner "+h.name,h.owner,H.ident(I.parentSource));
  eq("literal declaration "+h.name,get(h.name).declaration,parent.find(d=>d.name===h.name).declaration);
  eq("literal recorded span "+h.name,h.declaration,get(h.name).declaration);
 }
 eq("guard proof literal",get("zero_growing_guard").body,parent.find(d=>d.name==="zero_following_guard").body);
 eq("guard provenance flag",api.guard_generalization.proof_body_literal,true);
 eq("new guard inlet full type",get("zero_growing_guard").binders.includes("(guard : GuardedAlphabet y inlet rb)"),true);
 eq("old guard inlet one",parent.find(d=>d.name==="zero_following_guard").binders.includes("(guard : GuardedAlphabet y 1 rb)"),true);
 const pa=A(I.publicAudit,P),fa=A(I.fullAudit,P),oldA=A(I.parentFull,P);
 const count=xs=>({queries:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(x=>/\brfl\b/.test(x.proof)||/^constructor\b/.test(x.proof)).length});
 eq("public complete count",count(pa),{queries:2,arguments:26,bodies:1});
 eq("full complete count",count(fa),{queries:287,arguments:2299,bodies:157});
 eq("parent complete count",count(oldA),{queries:285,arguments:2273,bodies:156});
 eq("full query inventory",fa.map(a=>a.query),api.full_query_inventory);
 for(let i=0;i<oldA.length;i++)eq("literal inherited audit "+(i+1),fa[i].block,oldA[i].block);
 for(const d of pub)for(const [label,as]of [["public",pa],["full",fa]]){
  const a=as.find(a=>a.query===d.qualified);check(label+" own assertion "+d.name,!!a);if(!a)continue;
  eq(label+" argument names "+d.name,a.args,d.args);eq(label+" complete binders "+d.name,norm(a.binders),norm(d.binders));
  eq(label+" complete type/body "+d.name,norm(a.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  eq(label+" exact proof "+d.name,norm(a.proof),d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
  check(label+" own namespace before first use "+d.name,a.opens.includes(d.namespace));
 }
 function bodyNorm(s,qualified){
  if(qualified==="Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn")s=s.replace("let R := nextColumns g P\n","let R := nextColumns g P; ");
  return norm(P.mask(s)).replace(/\s+([)\]}])/g,"$1");
 }
 for(const rec of api.used_imported){
  const a=fa.find(a=>a.query===rec.qualified);check("imported full assertion "+rec.name,!!a);if(!a)continue;
  eq("imported full args "+rec.name,a.args,rec.args);
  eq("imported full binder types "+rec.name,norm(a.binders),norm(rec.binders));
  eq("imported full statement/body "+rec.name,bodyNorm(a.type,rec.qualified),bodyNorm(rec.kind==="def"?rec.qualified+" "+rec.args.join(" ")+" ↔ ("+trim(rec.body)+")":rec.type,rec.qualified));
 }
 const carry=fa.find(x=>x.query==="DecimalDigits.carry");
 check("canonical carry assertion present",!!carry);
 eq("canonical recursive owner twice",(carry.type.match(/\bDecimalDigits\.carry\b/g)||[]).length,2);
 check("no wrong recursive owner in full audit",!/\bFoldedDecimal\.carry\b/.test(I.fullAudit));
 eq("source creation inverse",inv.source_creation.before,"");
 eq("source creation full bytes",inv.source_creation.after,I.source);
 eq("source creation identity",inv.source_creation.after_identity,H.ident(I.source));
 eq("public creation inverse",inv.public_creation.before,"");
 eq("public creation full bytes",inv.public_creation.after,I.publicAudit);
 eq("public creation identity",inv.public_creation.after_identity,H.ident(I.publicAudit));
 eq("full audit forward",inv.full_extension.prefix+I.parentFull+inv.full_extension.suffix,I.fullAudit);
 eq("full audit reverse",I.fullAudit.slice(inv.full_extension.prefix.length,I.fullAudit.length-inv.full_extension.suffix.length),I.parentFull);
 eq("full audit before identity",inv.full_extension.before_identity,H.ident(I.parentFull));
 eq("full audit after identity",inv.full_extension.after_identity,H.ident(I.fullAudit));
 const p=inv.partial_to_selected,sp=p.span;
 eq("partial identity",p.before_identity,H.ident(I.partial));
 eq("partial selected identity",p.after_identity,H.ident(I.source));
 eq("partial exact span",I.partial.slice(sp.offset,sp.offset+sp.before.length),sp.before);
 eq("partial forward",I.partial.slice(0,sp.offset)+sp.after+I.partial.slice(sp.offset+sp.before.length),I.source);
 eq("partial reverse",I.source.slice(0,sp.offset)+sp.before+I.source.slice(sp.offset+sp.after.length),I.partial);
 let forward=I.firstFull;
 for(const [i,s]of inv.first_full_to_selected.spans.entries()){eq("draft before unique "+i,forward.split(s.before).length,2);forward=forward.replace(s.before,s.after);}
 eq("draft exact forward",forward,I.source);
 let reverse=I.source;
 for(const [i,s]of [...inv.first_full_to_selected.spans].reverse().entries()){eq("draft after unique "+i,reverse.split(s.after).length,2);reverse=reverse.replace(s.after,s.before);}
 eq("draft exact inverse",reverse,I.firstFull);
 for(const d of clean(I.firstFull).filter(d=>!d.private)){
  const n=get(d.name);eq("draft public header unchanged "+d.name,n.header,d.header);
  if(d.kind==="def")eq("draft public body unchanged "+d.name,n.body,d.body);
 }
 const theorem=get("same_seventeen_tenth_return"),old=parent.find(d=>d.name==="same_seventeen_ninth_return"),data=get("SeventeenHighZeroTenthData");
 eq("identical original17 binders",theorem.binders,old.binders);
 eq("identical original17 arguments",theorem.args,old.args);
 eq("whole parent type recorded",api.prior_result_type,old.type);
 const and=P.top(theorem.type,"∧");
 eq("whole parent conclusion first",norm(theorem.type.slice(0,and).trim().slice(1,-1)),norm(old.type));
 eq("only guarded added result",norm(theorem.type.slice(and+1)),norm("(q 8 = 9 → g 9 = 0 → SeventeenHighZeroTenthData W P r u v q h p g)"));
 eq("parent called once",(theorem.body.match(/\bsame_seventeen_ninth_return\b/g)||[]).length,1);
 check("same old record applied",theorem.body.includes("have retained := same_seventeen_ninth_return L W P J a r u v q h p g b c e f old"));
 check("whole parent returned first",theorem.body.includes("refine ⟨retained, ?_⟩"));
 eq("no new caller input flag",supply.no_new_caller_room_age_or_canonical,true);
 eq("no new wrapper flag",supply.no_new_actual_wrapper,true);
 eq("no selected witness flag",supply.no_selected_witness,true);
 eq("new physical field count",F(data.body).length,23);
 eq("all new physical fields",F(data.body),supply.new_fields);
 eq("all parent ninth fields",F(parent.find(d=>d.name==="SeventeenNinthReturnData").body),supply.parent_ninth_fields);
 const entry=owners[H.ident(I.entryOwner).git_blob].decls.find(d=>d.name==="EightEntrySystem");
 eq("all original system fields",F(entry.body),supply.system_fields);
 const allowed=new Set([...data.args,"returnIndex","GuardedRColumn","carry","nextColumns","FirstGReturn"]);
 eq("public predicate lexical binding inventory",[...new Set(P.mask(data.body).match(/[A-Za-z_][A-Za-z_0-9']*/g)||[])].filter(x=>!allowed.has(x)),[]);
 const physical=[
  "intro q89 g90","zeroMode q89 g90","have room10 : 10 < W",
  "have widthTen : W = 10","have zero : carry r 0 = 0 := rfl",
  "rw [index] at rb10","actual_growing_cell W q 10 aq endQ (by omega) room10",
  "actual_ng_cell W r 10 ar endR room10","actual_ng_cell W u 10 au endU room10",
  "actual_ng_cell W v 10 av endV room10",
  "rw [g90, g80, gl9, gb8] at gc9","rw [g90, gl10, gb9] at gc10",
  "rw [out9, outLow9] <;> decide","rw [outLow10] at alphabet",
  "0 (carry (nextColumns g P) (P - 10)) gc10 alphabet",
  "rw [mapH 10 (by omega), hl10, hb10] at hc10",
  "rw [mapP 10 (by omega), pl10, pb10] at pc10",
  "rw [q913, ql10, qb9] at qc10","rc10 uc10 vc10 qRange",
  "have previous := returnNine returnIndex first","have lower : 10 ≤ returnIndex",
  "first.2.2.2.2.2 10 (by omega) later","have one := (gHigh high).1",
  "immediate.trans highHP","exact lowHP.mp small","have small := lowHP.mpr low"
 ];
 for(const x of physical)check("SAME physical join "+x,theorem.body.includes(x));
 const roomAt=theorem.body.indexOf("have room10 : 10 < W");
 for(const call of ["actual_growing_cell P g 10","actual_ng_cell P h 10","actual_ng_cell P p 10","actual_growing_cell W q 10","actual_ng_cell W r 10","actual_ng_cell W u 10","actual_ng_cell W v 10"])check("room before "+call,roomAt>=0&&roomAt<theorem.body.indexOf(call));
 check("exact original return predicate",data.body.includes("∀ returnIndex, FirstGReturn P g 8 returnIndex →\n    FirstGReturn P g 8 returnIndex"));
 check("delayed exact bound",data.body.includes("(returnIndex ≠ 10 → 11 ≤ returnIndex)"));
 check("immediate interior",data.body.includes("(returnIndex = 10 → returnIndex < W)"));
 check("Q9 boundary inner cut retained",data.body.includes("(q 10 = 9 → carry q (W - 11) = 1)"));
 check("no new existential witness",!/\bClassical\.choose\b|∃\s+(?:returnIndex|a|r|u|v|q|h|p|g|b|c|e|f)\b/.test(P.mask(theorem.body+" "+theorem.type+" "+data.body)));
 const peer=JSON.parse(I.parentPeer),receipt=JSON.parse(I.parentPeerReceipt);
 eq("parent peer exact source",peer.selected.source,H.ident(I.parentSource));
 eq("parent peer exact full",peer.selected.full,H.ident(I.parentFull));
 eq("parent peer exact public",peer.selected.public,H.ident(I.parentPublic));
 eq("parent peer source status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("parent receipt binds decision",receipt.decision,H.ident(I.parentPeer));
 eq("parent receipt same complete",api.parent_peer.complete,receipt.complete);
 eq("scope topic count",JSON.parse(I.topics).count,26);
 for(const [key,v]of Object.entries(api.execution))eq("execution zero "+key,v,0);
 return {schema:"p196.390.q617-high-zero-tenth-return.checks.v1",status:"SOURCE_TEXT_AND_DATA_ONLY_NOT_ELABORATION",total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),checks:out};
}
