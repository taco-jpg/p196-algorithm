"use strict";
return function review(input,H,S) {
 const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const identEq=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=s=>s.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ").replace(/\s+/g," ").trim();
 const pack=JSON.parse(input.completeBody),receipt=JSON.parse(input.receiptBody);
 const records=pack.records;const rec=p=>{const r=records.find(x=>x.path===p);if(!r)throw Error("Missing "+p);return r;};
 add("whole author carrier identity",identEq(H.ident(input.completeBody),receipt.complete));
 add("exact author carrier pin",H.ident(input.completeBody).git_blob==="6f7fe680aeeee376a2eda2ce2bee6c4364194286");
 add("22 distinct literal author records",records.length===22&&new Set(records.map(r=>r.path)).size===22);
 for(const r of records){
  add("literal member identity: "+r.path,identEq(H.ident(r.body),r.identity));
  const rm=receipt.members.find(x=>x.path===r.path);
  add("author receipt member join: "+r.path,!!rm&&identEq(r.identity,rm.identity));
 }
 const raw=rec("sources/P196/Direct196Nongrowth/TwoEntryTenOneThreeReturnCore.lean");
 const actual=rec("sources/P196/Direct196Nongrowth/TwoEntryActualTenOneThreeReturn.lean");
 const parent=rec("references/PARENT_ACTUAL.lean");
 const parentAudit=rec("references/PARENT_FULL_192_1426.lean").body;
 const api=JSON.parse(input.apiBody||rec("FULL_API.json").body),inv=JSON.parse(rec("EXACT_ADDITIVE_INVERSE.json").body);
 const pub=input.publicAudit||rec("audits/FULL_PUBLIC_9_74.lean").body;
 const full=input.fullAudit||rec("audits/FULL_PUBLIC_IMPORTED_201_1500.lean").body;
 const rd=S.scan(raw.body),ad=S.scan(actual.body),pd=S.scan(parent.body);
 const decls=rd.concat(ad).filter(d=>!d.private);
 const parseByOwner={};for(const r of records.filter(x=>/\.lean$/.test(x.path)&&/^references\//.test(x.path)&&!x.path.includes("FULL_"))){parseByOwner[r.identity.git_blob]=S.scan(r.body);}
 const pp=JSON.parse(input.parentDecisionBody),pr=JSON.parse(input.parentReceiptBody);
 add("parent decision full identity",identEq(H.ident(input.parentDecisionBody),pr.decision));
 add("parent decision exact pin",H.ident(input.parentDecisionBody).git_blob==="93ceab42642bc5c9590ec7499bf1e1718ec6d73f");
 add("parent full receipt exact pin",H.ident(input.parentReceiptBody).git_blob==="b61cd58194ebdb55f68c7ac7e2bc9f512abd5053");
 add("parent selected source same literal member",identEq(pp.selected.actual,parent.identity));
 add("parent selected audit same literal member",identEq(pp.selected.full_audit,H.ident(parentAudit)));
 add("parent review retained source-only scope",pp.verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED"&&pp.action_scope.native===0);
 add("source raw selected identity",raw.identity.git_blob==="e70b94efd6672fa9068bad0f5cc651fd6ba57f0a");
 add("source Actual selected identity",actual.identity.git_blob==="752056228876c5b52ebdfb233f180fbf321734f8");
 for(const [label,body,imports] of [
  ["raw",raw.body,["P196.Direct196Nongrowth.TwoEntryFirstCarryReturnCore"]],
  ["Actual",actual.body,["P196.Direct196Nongrowth.TwoEntryTenOneThreeReturnCore","P196.Direct196Nongrowth.TwoEntryActualTenOneExit"]]]){
  add(label+" exact direct imports",eq([...body.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),imports));
  add(label+" strict source options",eq([...body.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]));
  add(label+" no proof bypass or added axiom",!/\b(sorry|admit|native_decide)\b/.test(norm(body))&&!/^\s*(axiom|opaque)\b/m.test(body));
 }
 add("nine new public declarations",decls.length===9);
 add("74 explicit public arguments",decls.reduce((n,d)=>n+d.arity,0)===74);
 add("five new predicate bodies",decls.filter(d=>d.kind==="def").length===5);
 add("API exact counts",eq(api.public_counts,{declarations:9,arguments:74,predicate_bodies:5})&&eq(api.combined_counts,{declarations:201,arguments:1500,predicate_bodies:109}));
 for(const d of decls){
  const a=api.public.find(x=>x.qualified===d.qualified);
  add("API literal header: "+d.name,!!a&&a.header===d.header);
  add("API explicit arguments: "+d.name,!!a&&eq(a.args,d.args)&&a.arity===d.arity&&a.binders===d.binders);
  add("API complete type/body: "+d.name,!!a&&a.type===d.type&&a.body===d.body&&a.declaration===d.declaration);
  const owner=rd.includes(d)?raw:actual;
  add("API exact owner: "+d.name,!!a&&identEq(a.owner,owner.identity)&&a.path===owner.path);
  const applied=d.qualified+" "+d.args.join(" ");
  const expected=d.kind==="def"
   ? "example "+d.binders+" : "+applied+" ↔ ("+d.body+") := by exact Iff.rfl"
   : "example"+d.header.replace(/^theorem [^\s]+/,"")+" := by exact "+applied;
  add("public audit entire type/body and ordered application: "+d.name,norm(pub).includes(norm(expected)));
  add("combined audit entire type/body and ordered application: "+d.name,norm(full).includes(norm(expected)));
 }
 const queries=s=>[...s.matchAll(/^#print axioms ([^\s]+)\s*$/gm)].map(m=>m[1]);
 add("public axiom queries ordered and complete",eq(queries(pub),decls.map(d=>d.qualified)));
 add("combined 201 axiom queries",queries(full).length===201);
 add("inherited 192 axiom queries exact",eq(queries(full).slice(0,192),queries(parentAudit))&&queries(parentAudit).length===192);
 add("new final nine query order",eq(queries(full).slice(192),decls.map(d=>d.qualified)));
 add("entire inherited audit literal",full.includes(parentAudit));
 add("combined argument count inherited1426 plus new74",1426+decls.reduce((n,d)=>n+d.arity,0)===1500);
 add("combined body count inherited104 plus new5",104+decls.filter(d=>d.kind==="def").length===109);
 for(const [label,body] of [["public",pub],["full",full]]){
  const rawApply=body.indexOf("exact Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.three_low_following_return");
  const rawNeed=body.lastIndexOf("example",rawApply);
  const rawOpen=body.indexOf("open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore");
  const actualNeed=body.indexOf("Direct196Nongrowth.TwoEntryActualTenOneThreeReturn.TenOneThreeAt t W P w d p g ↔");
  const actualOpen=body.indexOf("open Direct196Nongrowth.TwoEntryActualTenOneThreeReturn");
  add(label+" raw local predicate namespace before use",rawNeed>=0&&rawOpen>=0&&rawOpen<rawNeed,{open_offset:rawOpen,use_offset:rawNeed});
  add(label+" Actual local predicate namespace before use",actualNeed>=0&&actualOpen>=0&&actualOpen<actualNeed,{open_offset:actualOpen,use_offset:actualNeed});
  add(label+" explicit following-data let separator",body.includes("(let j := i + 1;\n  g j ≤ 10"));
 }
 for(const a of api.imported_full_bodies){
  const ds=parseByOwner[a.owner.git_blob]||[];const d=ds.find(x=>x.qualified===a.qualified);
  add("imported exact declaration/header: "+a.name,!!d&&norm(a.declaration)===norm(d.declaration)&&a.header===d.header);
  add("imported exact full type/body: "+a.name,!!d&&a.type===d.type&&norm(a.body)===norm(d.body));
  add("imported complete explicit arguments: "+a.name,!!d&&eq(a.args,d.args)&&a.arity===d.arity&&a.binders===d.binders);
  const owner=records.find(x=>x.identity.git_blob===a.owner.git_blob);
  add("imported defining-owner identity: "+a.name,!!owner&&identEq(a.owner,owner.identity));
 }
 add("seven imported defining records",api.imported_full_bodies.length===7);
 const donor=parseByOwner["d5d0f38bacd751bf54667c0addaba97ffbaf5519"];
 for(const c of api.private_helper_copies){
  const d=rd.find(x=>x.name===c.selected.name),o=donor.find(x=>x.name===c.donor.name);
  add("private helper complete literal donor: "+d.name,!!o&&d.declaration===o.declaration);
  add("private helper metadata exact: "+d.name,c.selected.declaration===d.declaration&&c.donor.declaration===o.declaration);
  add("private helper owner pinned: "+d.name,c.donor_identity.git_blob==="d5d0f38bacd751bf54667c0addaba97ffbaf5519");
 }
 const pc=inv.parent_constructions;
 for(const [n,pn,key,pre,tail] of [
  ["TenOneThreeAt","TenOneExitAt","old_at","at_prefix","at_tail"],
  ["ActualTenOneThreeHistory","ActualTenOneExitHistory","old_history","history_prefix","history_tail"]]){
  const d=ad.find(x=>x.name===n),p=pd.find(x=>x.name===pn);
  add("inverse literal parent definition: "+n,pc[key]===p.declaration);
  add("complete old body retained with same witnesses: "+n,d.body===pc[pre]+p.body+"\n"+pc[tail]);
  add("existing parent is first result: "+n,d.body.startsWith(pc[pre]));
 }
 const endpoint=ad.find(x=>x.name==="retain_same_one_three"),oldEndpoint=pd.find(x=>x.name==="retain_same_one_exit");
 add("original nine binders literal",endpoint.binders===oldEndpoint.binders&&endpoint.binders===api.original_nine&&endpoint.arity===9);
 add("original nine owner exact",identEq(api.original_nine_owner,parent.identity));
 add("full old endpoint declaration metadata literal",api.full_parent_statement===oldEndpoint.declaration);
 add("parent endpoint called exactly once",endpoint.body.split("retain_same_one_exit t P d p g ht old fourth start").length-1===1);
 add("same selected canonical w reused",endpoint.body.includes("enrich_same_one_three t W P w d p g coupled (oneEnrich q10)")&&!/canonical_exists|canonical_unique|previous_columns/.test(endpoint.body));
 for(const r of inv.existing_sources_unchanged)add("inverse unchanged owner: "+r.path,identEq(r.identity,rec(r.path).identity));
 for(const n of inv.new_files){
  const r=rec(n.path);
  add("exact additive source/inverse: "+n.path,n.body===r.body&&identEq(n.identity,r.identity)&&n.operation==="ADD_EXACT_OVERLAY_MEMBER"&&n.inverse==="REMOVE_ONLY_THIS_ADDED_MEMBER");
 }
 const beforeRaw=inv.preserved_drafts[0],beforeActual=inv.preserved_drafts[1];
 let rf=beforeRaw.body,af=beforeActual.body;
 for(const [i,draft] of inv.preserved_drafts.entries())add("preserved draft exact identity "+i,identEq(H.ident(draft.body),draft.identity));
 for(const c of inv.proof_only_draft_changes){
  const count=rf.split(c.before).length-1+af.split(c.before).length-1;
  add("exact draft-delta occurrences: "+c.label,count===c.count);
  rf=rf.split(c.before).join(c.after);af=af.split(c.before).join(c.after);
 }
 add("full forward raw draft correction",rf===raw.body);
 add("full forward Actual draft correction",af===actual.body);
 let rr=raw.body,ar=actual.body;
 for(const c of [...inv.proof_only_draft_changes].reverse()){rr=rr.split(c.after).join(c.before);ar=ar.split(c.after).join(c.before);}
 add("full inverse raw draft recovery",rr===beforeRaw.body);
 add("full inverse Actual draft recovery",ar===beforeActual.body);
 for(const [label,before,after] of [["raw",S.scan(beforeRaw.body),rd],["Actual",S.scan(beforeActual.body),ad]]){
  const a=before.filter(d=>!d.private),b=after.filter(d=>!d.private);
  add(label+" draft public declarations unchanged",eq(a.map(d=>[d.name,d.kind,d.header,d.binders,d.args,d.type,d.kind==="def"?d.body:null]),b.map(d=>[d.name,d.kind,d.header,d.binders,d.args,d.type,d.kind==="def"?d.body:null])));
 }
 const scalar=rd.find(d=>d.name==="three_low_following_return").body;
 for(const [name,span] of [
  ["arbitrary next index and positive interior","let j := i + 1"],
  ["complete guard supplier","guarded_r_column P g j ag gend guard"],
  ["high case uses actual SourceGuard","have guarded := rcolumn.2.2.2.2.2.2.2.1"],
  ["full modulo reduction bounded below ten","Nat.mod_eq_of_lt (by omega)"],
  ["complete physical state first","exact ⟨retained, cap, rcolumn, immediate, restriction⟩"],
  ["same supplied return index","intro returnIndex first"],
  ["first-return zero prefix contradiction","first.2.2.2.2.2 j"],
  ["conditional q9 or q18 split","have qcases :"]])add("source port join: "+name,scalar.includes(span));
 const actualProof=ad.find(d=>d.name==="three_exit_return_from_retained").body;
 for(const [name,span] of [
  ["select retained full u1 alternatives","small.2.2.1 u1"],
  ["all h/p port bounds actual","carry_bounded h P ah.2.2.1"],
  ["same low-exit predicate","small.2.2.2.2.2"],
  ["existing full state application","three_low_following_return W P q h p g 5 ctx room state"],
  ["existing k/return supplied once","continued.2 k returnIndex hk exitAt before first"],
  ["entire retained PostReturn same index","simpa only [atFive.1] using supplied.2.2"],
  ["no return replacement","sameReturn.1, sameReturn.2, post"]])add("Actual retained-state join: "+name,actualProof.includes(span));
 const enrich=ad.find(d=>d.name==="enrich_same_one_three").body;
 add("room internally derived from actual widths",enrich.includes("have sameMU : M = U := ports.1")&&enrich.includes("have sameLM : L + 1 = M := ports.2.2.2.1")&&enrich.includes("have room : 6 < W := by omega"));
 add("u1 internally derived without caller premise",enrich.includes("have u1 : columnSum u U 5 = 1 := by")&&enrich.includes("have qTen := two.2.2.2.1")&&enrich.includes("have qSeven := selected.1"));
 add("endpoint has no new predecessor call",!/previous_columns|canonical_exists|canonical_unique|actual_ten_eighteen/.test(enrich));
 const deps=JSON.parse(rec("DEPENDENCY_DELTA.json").body);
 add("minimal two nodes three direct edges",deps.new_nodes===2&&deps.new_direct_edges===3&&deps.nodes.reduce((n,x)=>n+x.imports.length,0)===3);
 add("parent dependency exact source-only peer",deps.nodes[1].imports[1].peer_decision===H.ident(input.parentDecisionBody).git_blob&&deps.nodes[1].imports[1].status==="SOURCE_API_ONLY_UNCOMPILED");
 add("no invented native event",inv.compiler_events===0||Array.isArray(inv.compiler_events)&&inv.compiler_events.length===0);

 if(input.correctionInverseBody){
  const correction=JSON.parse(input.correctionInverseBody),cc=JSON.parse(input.correctionCompleteBody),cr=JSON.parse(input.correctionReceiptBody);
  add("correction whole carrier identity",identEq(H.ident(input.correctionCompleteBody),cr.complete));
  add("correction whole seven-member carrier",cc.records.length===7&&cr.member_count===7);
  add("original author carrier retained",cc.prior_complete.git_blob==="6f7fe680aeeee376a2eda2ce2bee6c4364194286"||cc.prior_complete==="6f7fe680aeeee376a2eda2ce2bee6c4364194286");
  for(const r of cc.records){
   add("correction member hash: "+r.path,identEq(H.ident(r.body),r.identity));
   const m=cr.members.find(x=>x.path===r.path);
   add("correction receipt join: "+r.path,!!m&&identEq(m.identity,r.identity));
  }
  for(const [i,c] of correction.audit_changes.entries()){
   const old=rec(i===0?"audits/FULL_PUBLIC_9_74.lean":"audits/FULL_PUBLIC_IMPORTED_201_1500.lean").body;
   const selected=i===0?pub:full;
   add("audit correction before identity "+i,identEq(H.ident(old),c.before));
   add("audit correction selected identity "+i,identEq(H.ident(selected),c.after));
   let forward=old;
   for(const [j,s] of c.spans.entries()){
    add("audit namespace unique forward anchor "+i+"/"+j,forward.split(s.before).length-1===1);
    forward=forward.replace(s.before,s.after);
   }
   add("audit exact whole forward "+i,forward===selected);
   let reverse=selected;
   for(const [j,s] of [...c.spans].reverse().entries()){
    add("audit namespace unique reverse anchor "+i+"/"+j,reverse.split(s.after).length-1===1);
    reverse=reverse.replace(s.after,s.before);
   }
   add("audit exact whole inverse "+i,reverse===old);
   add("audit only two opens "+i,c.spans.length===2&&c.spans.every(s=>s.after.replace(/^open [^\n]+\n\n/,"")===s.before));
  }
  const originalApi=JSON.parse(rec("FULL_API.json").body),recoveredApi={...api};delete recoveredApi.audit_selection;
  add("corrected API only appends audit selection",eq(originalApi,recoveredApi));
  add("corrected API public audit exact",identEq(H.ident(pub),api.audit_selection.public));
  add("corrected API full audit exact",identEq(H.ident(full),api.audit_selection.full));
  add("correction source identities unchanged",identEq(correction.sources_unchanged[0],raw.identity)&&identEq(correction.sources_unchanged[1],actual.identity));
  const prefix=s=>s.slice(s.indexOf("open "),s.indexOf("\ndef ")).trim();
  const assertion=d=>{
   const call=d.qualified+" "+d.args.join(" ");
   return d.kind==="def"?
    "example "+d.binders+" :\n    "+call+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl\n\n#print axioms "+d.qualified+"\n":
    "example\n    "+d.binders+" :\n    "+d.type+" := by\n  exact "+call+"\n\n#print axioms "+d.qualified+"\n";
  };
  const section=(s,ds)=>[prefix(s),"open "+ds[0].namespace,...ds.filter(d=>!d.private).map(assertion)].join("\n\n");
  const sections=section(raw.body,rd)+"\n\n"+section(actual.body,ad)+"\n";
  const imports="import P196."+rd[0].namespace+"\nimport P196."+ad[0].namespace+"\n";
  add("independent full public audit reconstruction",pub===imports+"\n"+sections);
  add("independent full combined audit reconstruction",full===imports+parentAudit+"\n\n"+sections);
 }

 return {schema:"p196.u1-three-return.independent-checks.v1",source_only:true,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),checks};
};