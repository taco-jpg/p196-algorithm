function reviewOneFour427Core(inputs, helpers) {
  const H=Function(helpers.H)();
  const E=Function(helpers.E+";return {apiDecl,publicExample,binderArgs,decl};")();
  const R=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")();
  const X=Function(helpers.X+";return assertionBlocks;")();
  const F=Function(helpers.F+";return {rightSpineFields,proofTupleNames};")();
  const rows=[];
  const check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail:detail===undefined?null:detail});
  const equal=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
  const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
  const query=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1].trim());
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
  const defs=s=>[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z_][A-Za-z0-9_']*)\b/gm)].map(x=>({private:!!x[1],kind:x[2],name:x[3]}));
  const s=inputs.SOURCE,p=inputs.PARENT,pub=inputs.PUBLIC,full=inputs.FULL;
  const pin=JSON.parse(inputs.REVIEW_INPUT_MAP);
  for(const [key,id] of Object.entries(pin.identities)) equal("identity:"+key,H.ident(inputs[key]),id);
  equal("selected-source",H.ident(s),{bytes:12309,sha256:"70ac65f3535600c33777eff5700af59cd3c4a6ae8d8325c0faabf62a8e08e9c6",git_blob:"5299203d03a8ef6dcad3cbabd183b4df69f96cda"});
  equal("selected-parent",H.ident(p),{bytes:28690,sha256:"fed66301aac318b9a8d7bb00f6f977c3b2188030b69142da7ee3d840d79fdbec",git_blob:"50fba7a908e579a5cce20056ae4e1c3ae9042171"});
  equal("direct-import",imports(s),["P196.Direct196Nongrowth.TwoEntryBothReversedNineTransport"]);
  equal("source-options",s.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  check("no-proof-hole-or-new-axiom",!/\b(sorry|admit|axiom|native_decide|by_contra|Nat\.find)\b/.test(R.maskLeanPreservingLength(s).replace(/^#print axioms .+$/gm,"")));
  equal("namespace",s.match(/^namespace .+$/gm),["namespace Direct196Nongrowth.TwoEntryBothReversedOneFourExit"]);
  equal("namespace-end",s.match(/^end .+$/gm),["end Direct196Nongrowth.TwoEntryBothReversedOneFourExit"]);
  const inventory=defs(s),publicNames=inventory.filter(x=>!x.private).map(x=>x.name);
  equal("public-names",publicNames,["OneFourLowAt","OneFourExitData","one_four_to_existing_exit"]);
  equal("public-arities",publicNames.map(n=>E.apiDecl(s,n).arity),[9,10,22]);
  equal("source-own-queries",query(s),publicNames);
  const copied=["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","packed_growing","physical_cells","next_at"];
  for(const name of copied) {
    const a=E.apiDecl(s,name),b=E.apiDecl(p,name);
    for(const part of ["kind","header","binders","type","args","arity","body","declaration"])
      equal("literal-copy:"+name+":"+part,a[part],b[part]);
  }
  equal("private-name-inventory",inventory.filter(x=>x.private).map(x=>x.name),copied.concat("zero_packed_one_four_following"));
  const theorem=E.apiDecl(s,"one_four_to_existing_exit"),scalar=E.apiDecl(s,"zero_packed_one_four_following");
  equal("22-input-parent-match",theorem.binders,E.apiDecl(p,"both_reversed_one_step").binders.replace("H4NineAt W P q h p g u v i 1 9 9 1 0 1 0","BothReversedOneFourAt W P q h p g u v i"));
  equal("scalar-19-inputs",scalar.arity,19);
  const contract=JSON.parse(inputs.CONTRACTS);
  for(const d of contract.declarations) {
    const a=E.apiDecl(s,d.name);
    for(const part of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])
      equal("contract:"+d.name+":"+part,a[part],d[part]);
  }
  const fieldList=n=>F.rightSpineFields(E.apiDecl(s,n).body,R.maskLeanPreservingLength);
  equal("low-full-fields",fieldList("OneFourLowAt"),contract.low_fields);
  equal("exit-full-fields",fieldList("OneFourExitData"),contract.exit_fields);
  equal("low-field-count",fieldList("OneFourLowAt").length,20);
  equal("exit-field-count",fieldList("OneFourExitData").length,10);
  equal("whole-before-field",fieldList("OneFourExitData")[2].text,"(∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t)");
  equal("state-destructure",F.proofTupleNames(theorem.body,"rcases state with"),["_band","_oldCells","_hin","_hback","_pin","_pback","_h1","_p4","hl","hb","pl","pb","_oldPhase","qModes"]);
  equal("exit-constructor",F.proofTupleNames(theorem.body,"refine ⟨kept"),["kept","exited","before","strict","same","old0","in0","outer0","qb1","?_"]);
  equal("low-constructor",F.proofTupleNames(theorem.body,"refine ⟨fullLow"),["fullLow","retained","hl","hb","pl","pb","h10","pSmall","hl1","pl0","pEq","gEq","gSmall","q9","?_","in0","?_","ql0","qb1","qbi1"]);
  equal("parent-14-fields",F.rightSpineFields(E.apiDecl(p,"BothReversedOneFourAt").body,R.maskLeanPreservingLength).length,14);
  const scalarFields=F.rightSpineFields(scalar.type,R.maskLeanPreservingLength);
  equal("scalar-14-correlated-fields",scalarFields.length,14);
  equal("scalar-fields-literal",scalarFields,contract.scalar_consequent_fields);
  const publicBlocks=X(pub),parentBlocks=X(inputs.PARENT_FULL),fullBlocks=X(full);
  equal("public-query-count",query(pub).length,3);
  equal("public-assertion-count",publicBlocks.length,3);
  equal("parent-query-count",query(inputs.PARENT_FULL).length,359);
  equal("parent-assertion-count",parentBlocks.length,359);
  equal("full-query-count",query(full).length,362);
  equal("full-assertion-count",fullBlocks.length,362);
  for(let i=0;i<publicNames.length;i++) {
    const d=E.apiDecl(s,publicNames[i]),expected=E.publicExample(d);
    equal("new-full-contract:"+d.name,norm(publicBlocks[i]),norm(expected));
    equal("new-query:"+d.name,query(pub)[i],d.qualified);
    equal("appended-assertion:"+d.name,fullBlocks[parentBlocks.length+i],publicBlocks[i]);
    if(d.kind==="def")check("complete-predicate-body:"+d.name,publicBlocks[i].includes(d.body));
    else check("complete-ordered-application:"+d.name,publicBlocks[i].includes("exact "+d.qualified+" "+d.args.join(" ")));
  }
  for(let i=0;i<parentBlocks.length;i++) {
    equal("inherited-full-assertion:"+i,fullBlocks[i],parentBlocks[i]);
    equal("inherited-axiom-query:"+i,query(full)[i],query(inputs.PARENT_FULL)[i]);
  }
  equal("complete-query-append",query(full),query(inputs.PARENT_FULL).concat(query(pub)));
  const fullBodyBlocks=fullBlocks.filter(b=>/\brfl\b/.test(b)||/SameIncomingDigits[\s\S]*constructor[\s\S]*h\.width, h\.columns, h\.carry_bounds, h\.digits/.test(b));
  equal("full-body-count",fullBodyBlocks.length,204);
  equal("public-body-count",publicBlocks.filter(b=>/\brfl\b/.test(b)).length,2);
  const newOpens=s.match(/^open .+$/gm)||[];
  for(const line of newOpens)check("public-namespace-scope:"+line,pub.includes(line));
  check("public-explicit-autoImplicit",pub.includes("set_option autoImplicit false"));
  check("public-no-proof-hole",!/\b(sorry|admit|axiom|native_decide)\b/.test(R.maskLeanPreservingLength(pub).replace(/^#print axioms .+$/gm,"")));
  const required=[
    ["kept-before-destruction","have kept := state","rcases state with"],
    ["room-before-physical-cells","have nextRoom : i + 1 < W","have cells := physical_cells"],
    ["strict-before-room","have strict : i < j","have nextRoom : i + 1 < W"],
    ["whole-cells-before-destruction","have retained := cells","rcases cells with"]
  ];
  for(const [id,a,b] of required) {
    const body=id.includes("room")||id.includes("strict")?E.apiDecl(s,"next_at").body:theorem.body;
    check(id,body.indexOf(a)>=0&&body.indexOf(b)>body.indexOf(a));
  }
  for(const text of ["rw [hl, hb] at hc","rw [pl, pb] at pc","simp only [previous] at qc","obtain ⟨same, fullLow⟩ := lowAt (by omega)"])
    check("actual-map-join:"+text,theorem.body.includes(text));
  check("scalar-full-Q9-cases",scalar.body.includes("rcases parts with small | boundary | high")&&scalar.body.includes("rcases phase with zero | oldNine"));
  check("scalar-H9-contradiction",scalar.body.includes("have hNotNine : h ≠ 9")&&scalar.body.includes("have p9 : p = 9")&&scalar.body.includes("rcases domain with nineG | lowG"));
  check("no-new-exit-selection",!/\b(Nat\.find|choose|Classical\.choose|exists_choose)\b/.test(R.maskLeanPreservingLength(s)));
  const peer=JSON.parse(inputs.PARENT_PEER_DECISION),receipt=JSON.parse(inputs.PARENT_PEER_RECEIPT);
  equal("parent-peer-selection",peer.selected.source,H.ident(p));
  equal("parent-peer-full-selection",peer.selected.full,H.ident(inputs.PARENT_FULL));
  equal("parent-peer-status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  equal("parent-peer-receipt-decision",receipt.decision,H.ident(inputs.PARENT_PEER_DECISION));
  equal("parent-peer-receipt-status",receipt.status,peer.status);
  return {schema:"p196.392.one-four.independent-core-checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
}

function reviewOneFour427Metadata(I, helpers) {
 const H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl,binderArgs};")(),R=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(helpers.X+";return assertionBlocks;")(),F=Function(helpers.F+";return {rightSpineFields};")();
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail:detail??null}),equal=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b}),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),hist=JSON.parse(I.HISTORY);
 const audit=s=>{const blocks=X(s),qs=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());return blocks.map((block,k)=>{const colon=R.topBoundary(block,"colon"),assign=R.topBoundary(block,"assign");if(colon<0||assign<colon)throw Error("audit boundary "+k);const binders=block.slice("example".length,colon).trim();return {query:qs[k],block,binders,args:E.binderArgs(binders),type:block.slice(colon+1,assign).trim(),proof:block.slice(assign+2).trim().replace(/^by\b\s*/,"")};});};
 const pub=audit(I.PUBLIC),full=audit(I.FULL),parent=audit(I.PARENT_FULL);
 equal("all-public-argument-count",pub.reduce((n,x)=>n+x.args.length,0),41);
 equal("all-parent-argument-count",parent.reduce((n,x)=>n+x.args.length,0),3290);
 equal("all-full-argument-count",full.reduce((n,x)=>n+x.args.length,0),3331);
 equal("API-inventory",A.counts,{own_declarations:12,private_helpers:9,public:[3,41,2],parent:[359,3290,202],full:[362,3331,204]});
 equal("API-source",A.source,H.ident(I.SOURCE));
 equal("API-public",A.public_audit,H.ident(I.PUBLIC));
 equal("API-full",A.full_audit,H.ident(I.FULL));
 equal("API-declaration-order",A.declarations.map(x=>x.name),JSON.parse(I.CONTRACTS).declarations.map(x=>x.name));
 for(const d of A.declarations){
  const actual=E.apiDecl(I.SOURCE,d.name);
  for(const key of ["qualified","namespace","kind","header","binders","args","arity","type","body","declaration"])equal("own-API:"+d.name+":"+key,actual[key],d[key]);
  equal("own-API-owner:"+d.name,d.owner,H.ident(I.SOURCE).git_blob);
  equal("own-API-fragment:"+d.name,H.ident(d.declaration),d.identity);
  equal("own-API-offset:"+d.name,I.SOURCE.slice(d.offset,d.offset+d.declaration.length),d.declaration);
 }
 const namespaceAt=(s,offset)=>{const st=[];for(const m of R.maskLeanPreservingLength(s).slice(0,offset).matchAll(/^(namespace|section)(?:[ \t]+([^ \t\n]+))?[ \t]*$|^end(?:[ \t]+([^ \t\n]+))?[ \t]*$/gm)){if(m[1])st.push({kind:m[1],name:m[2]||""});else{const e=st.pop();if(!e||(m[3]&&e.name!==m[3]))throw Error("namespace stack");}}return st.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");};
 equal("used-public-count",A.used_public.length,12);
 equal("primitive-count",A.primitive_used.length,7);
 for(const d of A.used_public.concat(A.primitive_used)){
  const owner=I["OWNER:"+d.source_identity.git_blob];
  equal("import-owner:"+d.qualified,H.ident(owner),d.source_identity);
  equal("import-full-span:"+d.qualified,owner.slice(d.offset,d.offset+d.declaration.length),d.declaration);
  equal("import-fragment:"+d.qualified,H.ident(d.declaration),d.identity);
  equal("import-namespace:"+d.qualified,namespaceAt(owner,d.offset),d.namespace);
  if(d.name!=="carry"){
   const own=E.apiDecl(owner,d.name);
   for(const key of ["qualified","kind","header","binders","type","args","arity","body","declaration"])equal("import-contract:"+d.qualified+":"+key,own[key],d[key]);
  }else{
   equal("carry-canonical-owner",d.qualified,"DecimalDigits.carry");
   equal("carry-recursive-definition",d.declaration,"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
  }
  const requests=full.filter(x=>x.query===d.qualified);
  equal("import-audit-count:"+d.qualified,requests.length,d.audit_requests.length);
  for(let i=0;i<requests.length;i++){
   const a=requests[i],saved=d.audit_requests[i];
   for(const key of ["query","binders","args","type","proof"])equal("import-audit-record:"+d.qualified+":"+i+":"+key,a[key],saved[key]);
   equal("import-audit-binders:"+d.qualified+":"+i,norm(a.binders),norm(d.binders));
   equal("import-audit-arguments:"+d.qualified+":"+i,a.args,d.args);
   if(d.name!=="carry"){
    const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔\n    (":" =\n    (")+d.body+")":d.type;
    equal("import-audit-full-type:"+d.qualified+":"+i,norm(a.type),norm(type));
    const proof=d.kind==="def"?(d.type==="Prop"?"exact Iff.rfl":"exact rfl"):"exact "+(d.name==="nine_band_step"?"@":"")+d.qualified+" "+d.args.join(" ");
    equal("import-audit-full-application:"+d.qualified+":"+i,norm(a.proof),norm(proof));
   }else{
    equal("carry-audit-full-type",a.type,"DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
    equal("carry-audit-proof",a.proof,"funext n\n  cases n <;> rfl");
   }
  }
 }
 for(const d of A.source_guard_audit){
  const r=full.filter(x=>x.query===d.query);check("full-source-guard-present",r.length>0);
  for(let i=0;i<r.length;i++)for(const k of ["binders","args","type","proof"])equal("guard-full-request:"+i+":"+k,r[i][k],d[k]);
 }
 equal("inverse-source-before",V.source_creation.before,"");equal("inverse-source-after",V.source_creation.after,I.SOURCE);equal("inverse-source-identity",V.source_creation.identity,H.ident(I.SOURCE));
 equal("inverse-public-before",V.public_creation.before,"");equal("inverse-public-after",V.public_creation.after,I.PUBLIC);equal("inverse-public-identity",V.public_creation.identity,H.ident(I.PUBLIC));
 const f=V.full_assembly;
 equal("inverse-full-parent",f.before,H.ident(I.PARENT_FULL));equal("inverse-full-selected",f.after,H.ident(I.FULL));
 equal("inverse-full-forward",f.prefix+I.PARENT_FULL+f.separator+f.suffix,I.FULL);
 equal("inverse-full-reverse",I.FULL.slice(f.prefix.length,I.FULL.length-f.separator.length-f.suffix.length),I.PARENT_FULL);
 equal("inverse-exact-new-import",f.prefix,"import P196.Direct196Nongrowth.TwoEntryBothReversedOneFourExit\n");
 equal("inverse-exact-new-audit-suffix",f.suffix,I.PUBLIC.slice(I.PUBLIC.indexOf("\n\n")+2));
 equal("inverse-helper-count",V.copied_private.length,8);
 for(const c of V.copied_private){
  equal("inverse-helper-source:"+c.name,I.SOURCE.slice(c.target_offset,c.target_offset+c.declaration.length),c.declaration);
  equal("inverse-helper-donor:"+c.name,I.PARENT.slice(c.offset,c.offset+c.declaration.length),c.declaration);
  equal("inverse-helper-identity:"+c.name,H.ident(c.declaration),c.identity);
  equal("inverse-helper-owner:"+c.name,c.owner,H.ident(I.PARENT));
  equal("inverse-helper-API:"+c.name,c.declaration,A.copied_private.find(x=>x.name===c.name).declaration);
 }
 const field=(source,name)=>F.rightSpineFields(E.apiDecl(source,name).body,R.maskLeanPreservingLength).map(x=>x.text);
 equal("API-start-projections",A.projections.start.map(x=>x.text),field(I.PARENT,"BothReversedOneFourAt"));
 equal("API-following-projections",A.projections.following.map(x=>x.text),field(I.SOURCE,"OneFourLowAt"));
 equal("API-result-projections",A.projections.result.map(x=>x.text),field(I.SOURCE,"OneFourExitData"));
 equal("supply-ordered-inputs",S.inputs,E.apiDecl(I.SOURCE,"one_four_to_existing_exit").args);
 equal("supply-arity",S.arity,22);equal("supply-start-field-count",S.start.whole_fields,14);equal("supply-next-field-count",S.following.whole_fields,20);
 equal("supply-source",S.source,H.ident(I.SOURCE));equal("supply-owner",S.start.owner,H.ident(I.PARENT));
 equal("supply-zero-native",S.native,0);
 equal("scope-no-wrapper",S.new_raw17_wrapper,false);equal("scope-no-new-witness",S.new_actual_witness,false);equal("scope-no-new-room",S.new_width_age_history_premise,false);equal("scope-no-return-claim",S.FirstGReturn_or_PostReturn_claim,false);
 check("construction-time-pending-retained",A.parent.peer.includes("PENDING_AT_CONSTRUCTION")&&S.parent_peer.includes("PENDING_AT_CONSTRUCTION")&&hist.construction_parent_peer==="PENDING_AT_CONSTRUCTION");
 equal("later-parent-decision",hist.later_parent_peer.decision,H.ident(I.PARENT_PEER_DECISION));equal("later-parent-receipt",hist.later_parent_peer.receipt,H.ident(I.PARENT_PEER_RECEIPT));
 equal("later-parent-complete",hist.later_parent_peer.complete,JSON.parse(I.PARENT_PEER_RECEIPT).complete.git_blob);
 const C=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT),D=JSON.parse(I.AUTHOR_DECISION);
 equal("author-complete-identity",receipt.complete,H.ident(I.AUTHOR_COMPLETE));equal("author-decision-identity",receipt.decision,H.ident(I.AUTHOR_DECISION));
 equal("author-member-count",C.members.length,16);equal("author-receipt-member-count",receipt.members.length,16);
 for(const m of C.members){
  equal("author-member-rehash:"+m.path,H.ident(m.body),m.identity);
  const r=receipt.members.find(x=>x.path===m.path);equal("author-member-receipt:"+m.path,r.identity,m.identity);equal("author-member-receipt-status:"+m.path,r.whole_read_exact,true);
 }
 for(const [key,k] of [["source","SOURCE"],["public","PUBLIC"],["full","FULL"]]){
  equal("author-selection:"+key,C.selected[key],H.ident(I[k]));equal("decision-selection:"+key,D.selected[key],H.ident(I[k]));equal("receipt-selection:"+key,receipt.selected[key],H.ident(I[k]));
 }
 const corr=JSON.parse(I.AUTHOR_CORRECTION);
 equal("original-checker-identity",H.ident(I.AUTHOR_ORIGINAL_CHECKER),corr.original_checker);
 equal("original-report-identity",H.ident(I.AUTHOR_ORIGINAL_REPORT),corr.original_report);
 equal("selected-checker-identity",H.ident(I.AUTHOR_CHECKER),corr.selected_checker);
 equal("selected-report-identity",H.ident(I.AUTHOR_REPORT),corr.selected_report);
 let forward=I.AUTHOR_ORIGINAL_CHECKER,reverse=I.AUTHOR_CHECKER;
 for(const s of corr.spans){equal("observer-before-unique",forward.split(s.before).length-1,1);forward=forward.replace(s.before,s.after);}
 for(const s of corr.spans.slice().reverse()){equal("observer-after-unique",reverse.split(s.after).length-1,1);reverse=reverse.replace(s.after,s.before);}
 equal("observer-forward-exact",forward,I.AUTHOR_CHECKER);equal("observer-reverse-exact",reverse,I.AUTHOR_ORIGINAL_CHECKER);
 const original=JSON.parse(I.AUTHOR_ORIGINAL_REPORT),selected=JSON.parse(I.AUTHOR_REPORT);
 equal("observer-original-failure",original.failed,[{name:"used.nine_band_step.call0",pass:false}]);
 equal("observer-original-count",[original.passed,original.total],[1337,1338]);equal("observer-selected-count",[selected.passed,selected.total],[1338,1338]);
 equal("observer-no-candidate-change",corr.candidate_changed,false);
 return {schema:"p196.392.one-four.independent-metadata-checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
}

function reviewOneFour427(inputs, helpers) {
 const a=reviewOneFour427Core(inputs,helpers),b=reviewOneFour427Metadata(inputs,helpers);
 const rows=a.rows.map(r=>({id:"core/"+r.id,pass:r.pass})).concat(b.rows.map(r=>({id:"metadata/"+r.id,pass:r.pass})));
 return {schema:"p196.392.one-four.independent-check-report.v1",status:rows.every(r=>r.pass)?"PASS_SOURCE_DATA_COMPARISONS":"FAIL",total:rows.length,passed:rows.filter(r=>r.pass).length,failed:a.failed.map(r=>({...r,id:"core/"+r.id})).concat(b.failed.map(r=>({...r,id:"metadata/"+r.id}))),comparisons:rows,counts:{own_declarations:12,literal_private_copies:8,new_scalar_helpers:1,public:[3,41,2],parent:[359,3290,202],full:[362,3331,204],caller_inputs:22,parent_state_fields:14,exit_fields:10,low_fields:20},execution:{Lean:0,native:0,host:0,provider:0,ref:0,branch:0,enumeration:0},qualification:"Source/API/audit/custody comparisons only; no Lean elaboration, executed axiom audit, kernel acceptance, or physical occurrence claim."};
}
return reviewOneFour427;
